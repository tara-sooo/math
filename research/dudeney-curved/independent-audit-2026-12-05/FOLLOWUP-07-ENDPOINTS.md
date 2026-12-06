# Follow-up 07: the two half-turn classes require a singleton, and cannot both be added-cut singletons

2026-12-06 JST. Parent independent audit c7dea3338bd7d696b4dd00f290f4565ab7717fa2.
Compression pin 7c6333b9a859903d23d6d8aa7310a9a4ff391139.
Use the previous actual synchronized exterior diagram and the two half-turn conclusion of FOLLOWUP-07-ANNULUS-COHOMOLOGY.md. Paper proof, no model/cover/pairing enumeration. All original Jordan/reflection hypotheses retained. This part uses R4 finite residual through the prior synchronized diagram, not a new proof of saturation.

## 1. Notation and necessary facts

Normalize T side 2, S side a=3^(1/4), 1<a<3/2. Let j_T,j_S be the distinct true exterior junction counts, q_X interior triples, d_X double exterior ports, s the number of split S tips, u=4-s. All three T tips are unsplit and each T side has an original open-side junction. We have

    j_X+q_X+d_X=4,  j_T>=3,j_S>=2,
    D=8-j_T-j_S<=3,  0<=s<=2.

D counts the degree-three vertices of the actual synchronized corner graph D'. When j_S=2 the junctions are on opposite open sides and all four S tips are unsplit. There are at most f=2 genuine passes. If k is the number of added exterior cuts, k<=f and k=f mod 2. Each added exterior cut is in the component of its genuine through-pass, along an actual synchronized flat path. In particular it cannot belong to a branch-free component. The earlier score excludes two passes when q_T+q_S=2 and there is no double port; hence k=2 forces D=3,j_T=3,j_S=2,s=0.

There are L_T=3+j_T+k_T, L_S=4+j_S-s+k_S refined exterior intervals, with k_T+k_S=k and m=(L_T+L_S)/2<=7, L_T<=8. Every exterior transport preserves orientation; same-polygon pairings reverse positive interval order and cross pairs preserve it. Positive cross length is required, and some T-T pair is required since 6>4a.

All corner components are trees or unicyclic. The component Y of the three T tips is a tree, has exactly one endpoint class, and

    d3_Y=1+u_Y+k_Y.

Every exterior vertex belongs to exactly one endpoint class, and that class lies in one corner component. For a tree component l=2+d3; for a unicyclic component l=d3, where l counts degree-one vertices, which are exactly the unsplit tips and added exterior cuts. Every component has even S-tip count, by its angle charge. A tree with any exterior vertices has exactly one exterior endpoint class. Use the ribbon/holonomy theorem of FOLLOWUP-06: the two exceptional half-turn classes, denoted H_1,H_2, are in one annular unicyclic component H, and are precisely its two exterior classes. No other exceptional class exists. A singleton flat is necessarily exceptional, since its entire exterior wedge is pi, giving half-turn holonomy. Here a singleton means an endpoint class consisting of exactly one physical exterior vertex, not an isolated graph vertex.

The positive angle-charge magnitudes in units pi in each component must be equal in T and S. They are 2/3 per T tip, 1/2 per S tip plus its port count if split, the port count (one or two) per original open-side junction, 1 per interior triple, and zero per ordinary or added flat. Equivalently write the charge of any original junction as its base port one plus an extra unit if double, and that extra unit or a triple as a branch's charge. No branch charge is double-counted.

For any endpoint class C let t,s_C count T and S tips and let F_C count all remaining exterior vertices (flats, including added). The holonomy formula yields, modulo 12,

    2t-3s_C+6(j_T(C)-j_S(C)) = 0 or 6,

respectively for identity or half-turn; here the j_X(C) terms count flat vertices in that placement, not the global true-junction count. Thus every class has even S-tip count. The parity of F_C is:
- for the Y class (t=3, identity): F_C = 1+s_C/2 mod 2;
- for every other identity class: F_C = s_C/2 mod 2;
- for either exceptional class: F_C = 1+s_C/2 mod 2.

The two exceptional classes contain no T tips. The genus-one equation is c=m-2<=5, so

    sum_C (|C|-2)=4.                                    (7)

## 2. Elementary endpoint rules

The following will be used repeatedly. They follow from actual interval matching and physical endpoints, not just from their numerical coordinates.

(a) Corresponding interval endpoints must belong to the same respective endpoint classes. In the same polygon the order is reversed. If two adjacent intervals at a flat are paired, their common physical endpoint has a loop connecting its two flags, hence is a singleton; their other endpoints are in the same class. Conversely a singleton flat must have its two incident intervals paired, since a loop at its only vertex uses those two flags. Distinct singleton flats require disjoint interval pairs.

(b) If a class contains exactly two S tips and no other vertices, the two intervals at one tip pair with the two at the other tip. No interval incident to both tips can be paired to itself. This statement includes split S tips; each physical exterior tip has two exterior flags.

(c) If a T side consists of two intervals, its middle flat belongs to a class V distinct from Y, and there is no other T interval with endpoint-class pair {Y,V}, then BOTH intervals must cross: pairing them with each other would make that middle flat a singleton, if such a singleton is forbidden in the case at hand. In the applications below “no other” excludes the other interval on this same side. If V contains only two S tips on the S exterior, while Y contains exactly one S flat and no S tips, the two cross partners are adjacent at that flat, on the same S side, and have total length <=a. This contradicts the length 2 of the T side. The same length contradiction holds whenever the two cross partners must be adjacent at a unique S flat of Y, even if their other S endpoints are not tips.

(d) A T interval between two classes none of whose S vertices is available for matching cannot cross. In particular if one endpoint class contains no S exterior vertex, it cannot cross. If there is exactly one T interval with its unordered pair of distinct endpoint classes, it cannot pair within T either.

(e) If the two S open-side junctions are on opposite sides, the two unsplit full sides are opposite, each S tip is incident to one full side of length a and one shorter interval when k_S=0. Two S tips in a size-two endpoint class must pair their length-a intervals with one another, so they cannot be the endpoints of the same full side. If they are on the same split side, their shorter intervals are adjacent and their pairing produces a singleton. Otherwise they are opposite tips, and their shorter intervals pair, identifying the two S open-side junctions.

## 3. No-singleton case is impossible

Assume all endpoint classes have at least two physical vertices.

### 3.1 The inventory is forced by (7)

The component H cannot contain all four S tips. Indeed its branch count would be at least u>=2, and Y requires at least one more branch. D<=3 would force u=2,D=3, but D=3 implies j_T=3,j_S=2 and u=4. By the same calculation Y and H together cannot contain all four S tips.

If neither exceptional class has S tips, each has an odd positive number of flats, hence size at least three by the no-singleton assumption. Together they contribute at least two to (7). If Y has no S tips it has at least four vertices (three T tips and an odd flat), contributing at least two; the four S tips elsewhere require at least two additional units of deficit (one identity class with four tips, or two with two tips and at least one flat each). If Y has two S tips its size is at least five (deficit at least three) and the remaining two S tips require at least one more. If Y has four S tips its size is at least eight, already too large. Each alternative exceeds four.

Therefore H contains exactly two S tips, both in one exceptional class B, and the other exceptional class F has only flats. Y contains no S tips, since otherwise Y and H would contain all four. The remaining two S tips must be in one identity class U. The lower bounds from parity and no singleton are

    Y: three T tips + at least one flat,  deficit >=2;
    F: at least three flats,              deficit >=1;
    B: two S tips,                         deficit >=0;
    U: two S tips + at least one flat,     deficit >=1.

Their sum is already four, so equality holds in every bound. Every other class consists of two flats. In particular the exact inventory is

    Y = 3 T tips + 1 flat,
    F = 3 flats,
    B = 2 S tips,
    U = 2 S tips + 1 flat.                               (8)

We now exclude (8) by the number of unsplit tips in B. This is a split on leaf budgets, not on general pairings.

### 3.2 Both tips in B unsplit

H requires at least two branches, Y at least one, so D=3 and j_T=3,j_S=2,s=0. All branch budgets and all leaves in Y,H are used by the three T tips and the two B tips. No added cut can occur: it would have to lie in a branch-containing component, and no such component has spare leaf capacity. Thus k=0. There are exactly 12 exterior intervals (m=6,c=4), so no other classes beyond (8).

By (e) the two B tips must be opposite tips (the same split side would give a singleton). Their shorter intervals identify the two S original open-side junctions. These two distinct flats cannot belong to Y, which contains just one flat. Since Y has no S tips and these are the only S flats, Y has NO S exterior vertex. All T intervals are incident to a T tip (j_T=3,k_T=0); none can cross, contradiction.

### 3.3 Exactly one tip in B unsplit

At least one S tip is split, so D<=2. H requires one branch, Y one, exhausting D=2. There is no room for added cuts, since every added cut must be in a branch component and the two leaf capacities are already full. With k=0, parity of 7+j_T+j_S-s and j_T+j_S=6 gives s odd. Thus s=1 and (j_T,j_S)=(3,3), m=6,c=4. The sole split S tip belongs to B.

Y contains only the three T tips and one flat, with one branch. It needs S charge at least 2, so its one flat must be an original S open-side junction and its branch must be S as well (either an S interior triple or a double port at that flat). Hence the H branch is T. The U component contains the other two unsplit S tips. With no branch it is a tree path, so its single flat must be an original T junction supplying the unit charge. The remaining two T original flats and one S original flat belong to F.

The T side with the U flat has two intervals with endpoint classes Y,U; no other T interval has that class pair. By (a),(c), both must cross. Their S partners attach at Y's sole S flat and go to the two unsplit tips in U. Their total length is <=a, whereas the T side has length 2. Contradiction.

This uses the stronger immediate length contradiction from (c); no classification of which S tips are adjacent is necessary.

### 3.4 Both tips in B split

Now s=2, D<=2, and U consists of the two unsplit S tips and one flat. If D=1, k=0, since the sole branch is in Y with its three tip leaves. If D=2, parity of 7+j_T+j_S-s+k=11+k forces k odd, hence k=1. In both cases m=6,c=4, so (8) accounts for all exterior classes.

H needs S charge at least 3 from its two split S tips. All its T exterior vertices are in F. In the following analysis a possible added cut has zero charge and each branch contributes only one extra unit.

* D=1. H is branch-free, so all three F flats must be original T junctions, supplying T charge 3. U needs an original T flat to balance its two unsplit S tips. Consequently j_T=4,j_S=3; Y's only flat is the one original S open-side junction. There is exactly one T side with two junctions. If the U flat is on that side, its interval to the other flat (in F) is the only T interval with pair {U,F}, and F has no S exterior vertex; rule (d) is a contradiction. Otherwise the U flat is on a side with two intervals, both forced to cross by (c). They meet the sole S flat of Y and have total <=a<2, contradiction.

* D=2,k=1, and H has no branch. Again F must contain three original T flats, all the T junctions (j_T=j_S=3 because s=2). U needs T positive charge and can receive it only from the remaining branch outside Y, since every original T flat is in H. The U component is a tree with its two unsplit tips and one added cut as leaves; its sole flat is the added cut. Y has the remaining original S flat. If the added cut is in S, F has no S exterior vertex and all T intervals have an F endpoint, preventing all cross transport. If it is in T, it splits one of the three T sides; the interval between it (U) and the original F flat is the unique T interval of pair {U,F}, and F has no S vertex, contradicting (d).

* D=2,k=1, and H has one branch. It must contain the added cut, since l_H=d3_H and both B tips are split. F consists of this cut and two other flats. To supply at least three T charge, both other flats must be original T junctions and the branch must be T. The two split S tips supply exactly three; the H component contains no original S open-side junction. U is a branch-free path with one original T flat; Y's sole S flat is the original S open-side junction (j_S=3,s=2). If the added cut is in T, F has no S exterior vertex. If it is on the same side as U's flat, the unique interval {U,F} cannot pair by (d). Otherwise U's side has two intervals and both cross by (c), giving the length contradiction. If the added cut is in S, the U T side likewise has two intervals, both forced to cross, giving the same length contradiction, since Y's sole S exterior vertex is still an original flat.

This completes the no-singleton exclusion. In particular at least one of the two half-turn classes is a SINGLE physical open-side vertex (original or added).

## 4. Exclude two singleton classes both consisting of added exterior cuts

Assume both H classes are singleton flats and both are added cuts. Then k=2 and the tight profile is j_T=3,j_S=2,D=3,s=0. H has precisely two degree-one vertices, hence d3_H=2. Its only exterior sites are zero-charge added flats. Both branches are interior triples (a double exterior port would be a further original exterior vertex). By charge equality one triple is T and the other S. The remaining branch is S in Y: T has only one branch in total, since j_T=3. Y has no S tips or added cuts, and the two H leaves are precisely the added cuts. Every other component is branch-free. The four unsplit S tips outside H,Y form two tree paths, with two S tips in each. Call their classes U,V. There are m=7,c=5, and these classes together with Y and the two singleton classes account for every exterior vertex.

All original junctions are allocated among Y,U,V. T has three original flats with unit charges; S has two original flats with base unit charges, plus one extra unit from the S branch in Y. (That last branch can be an interior triple or a double exterior port there; the formula uses the correct extra charge in either case.) Write t_Z,s_Z for original T and S flat counts in component Z. Charge equality gives

    s_Y=1+t_Y,
    t_U=1+s_U,  t_V=1+s_V,
    t_Y+t_U+t_V=3,  s_Y+s_U+s_V=2.                      (9)

There are only two alternatives: t_Y=1 and s_Y=2, with t_U=t_V=1,s_U=s_V=0; or t_Y=0 and s_Y=1, with, after naming U,V appropriately, t_U=2,s_U=1,t_V=1,s_V=0.

### 4.1 Both added cuts on T

If a T side contains exactly one added cut, it has three intervals and its added singleton's adjacent pair occupies two. The pair's outer endpoints are a T tip and the original flat on that side, so the original flat belongs to Y. Two added singleton cuts on different sides would force t_Y>=2, contrary to (9).

If both added cuts are on one side, there are four intervals, and their two adjacent singleton pairs must be disjoint, hence occupy respectively the first two and the last two. The original flat between the two pairs belongs to Y (it is identified with a T tip by each pair). Thus t_Y=1. The other two T sides have exactly two intervals each, with respective middle classes U,V. Neither side can self-pair (that would produce another singleton), and no other T interval has its class pair. All four intervals cross, total length 4. But S has no added cuts, and its full opposite sides each have endpoints at S tips outside Y. A cross partner for any of these four T intervals must have a Y endpoint, so neither full side can be used. The remaining S intervals have total length 2a<4, contradiction.

### 4.2 One added cut on each polygon

The T added singleton again forces its side's original flat into Y, hence t_Y=1 and both original S flats belong to Y. The adjacent pair at that added singleton leaves exactly one interval on its T side, with both endpoints in Y. This is the only T interval of type {Y,Y}; the other two T sides have endpoint pairs {Y,U},{Y,V}. Thus the leftover interval must cross.

The S added singleton cannot be on an originally split side: its adjacent paired intervals would identify the original flat (Y) with one S tip (U or V). It is therefore on a formerly full side, which is entirely occupied by its two adjacent paired intervals. Among the remaining S intervals none has two Y endpoints: the other full side connects tips, and the original two flats are on opposite sides, each connected only to tips by the split-side intervals. The {Y,Y} T interval has no S partner. Contradiction.

### 4.3 Both added cuts on S

There are exactly two intervals on each T side. If t_Y=1, the two intervals on the Y-flat side are of type {Y,Y}; the other two sides have types {Y,U},{Y,V} with one original flat each. No T-T pair is possible except between the two adjacent intervals on a single side, which would create another singleton. Thus all T intervals would cross, impossible since 6>4a.

So t_Y=0. By (9) the V class contains exactly one original T flat and exactly two S tips, with no S original flat. Its T side has two intervals of type {Y,V}; neither can pair within T (only each other, giving a forbidden third singleton). Both cross. Y has precisely one S exterior vertex, its sole original flat. Thus the two S partners attach at that same flat, on the same S side, and have total length <=a. This contradicts 2>a, irrespective of where the two S added singletons lie.

These contradictions prove that both exceptional classes cannot be added-cut singletons.

## 5. Remaining possibilities

Together with FOLLOWUP-07-ANNULUS-COHOMOLOGY.md, the only remaining affine family has mixed signs, rotation order exactly 12, and the previously obtained quadratic-extension glide constraints. Its exterior neighborhood is genus one, with a single annular corner component H carrying both half-turn endpoint classes. At least one is a singleton flat, but they cannot both be added-cut singletons.

The residual configurations are one singleton (original or added) with a nonsingleton second exceptional class, or two singletons with at least one original flat. In the latter case the branch/charge balance gives a useful short additional restriction: if both are original, H is branch-free and the two are single-port flats in opposite polygons; if exactly one is added, H has exactly one branch, which is an interior triple in the polygon opposite the original singleton, and the original has one port. Indeed H has no other exterior sites or leaves; the branch count equals the number of added singleton leaves, and positive charge must balance. A branch at the original double port would add charge on its own polygon with none opposite. This is not yet a contradiction for either remaining two-singleton pattern.

No full contradiction of the residual configurations is asserted. The proof here uses actual corner capacity/charge, actual endpoints and positive lengths; it does not run a model or pairing search. No new Lean implementation, kernel evaluation or literature priority investigation was performed.
