# Follow-up 05: all synchronized corner components are trees or unicyclic, and the T component is a tree

Parent independent audit 366cf3ae880c4596725698031eadac21ee931ac0.
Compression pin 7c6333b9a859903d23d6d8aa7310a9a4ff391139.
Use R4 finite residual saturation, R5's actual retained arcs and first-exit sectors, the analytic Connected theorem of FOLLOWUP-02, and the finite synchronized subdivision of FOLLOWUP-04-SYNCHRONIZED.md. No use of R3's finite claim, Half/Anchor, or enumeration.

## 1. Full rank exclusion including genuine passes

Let D' be the finite actual refined corner graph after all straight passes are synchronized. At every physical site all corner occurrences are retained, including the angle-pi through occurrence at a pass and any new flat synchronized cut. The corner edge is the actual intrinsic occurrence between T and S physical sites. At ordinary sites degree two; at interior triples and double exterior ports degree three; at unsplit tips and added exterior cuts degree one. Degrees of split tips are their actual owner counts. The total degree-three count is

    D=8-j_T-j_S<=3.

Every corner-graph component has the exact angle charge balance. Modulo pi, 2t-3s=0 mod6 for its T and S tip counts. Thus all three T tips belong to one component Y. In any connected component H with cycle rank beta_H, number of degree-one sites l_H and number of degree-three sites d3_H,

    l_H=2-2 beta_H+d3_H.

The three T tips are degree one, so d3_Y>=1. Previously this gave beta_Y<=1. We now exclude beta_Y=1 and any other beta_H>=2, even when genuine passes exist.

If beta_Y>=1, the budget forces beta_Y=1, d3_Y=3, l_Y=3. All degree-three sites are in Y, which has exactly the three T tips as its leaves.

If H!=Y has beta_H>=2, the budget forces beta_H=2, d3_H=2, l_H=0; Y has beta_Y=0, d3_Y=1,l_Y=3. Again all degree-three sites are consumed, by Y and H. Ranks higher than these are already impossible by the degree identity.

In both cases D=3, so j_T=3 and j_S=2, and there is exactly one true junction on every T open side. By the opposite-S-tip owner exclusion, the two S junctions are on opposite open sides and all four S tips are unsplit. Two opposite S sides are full length a, and other original S exterior intervals are shorter.

**New point: there can be no added exterior flat cut in these rank profiles.** By the synchronization construction each added exterior cut is the end of a flat path beginning at a genuine through-pass point (the other kind of flat path connects two such passes). Each such pass is a degree-three site of D'. Hence any added exterior cut must lie in Y in the first profile, or in Y or H in the second. But all the degree-one capacities of these components are already consumed: Y has precisely its three T tips, H has no leaves. Contradiction. Thus the added exterior cut count is zero. This deduction does not require f=0: pass-to-pass synchronization paths can still exist, and there may be any number of ordinary flat internal subdivision points.

The four S tips are now in components with no degree-three sites, outside Y and outside H when present. By the angle charge mod pi each such component contains an even number of S tips, and since each is a leaf it is a path. There are exactly two path components with two S tips each. All degree-three sites (including any genuine pass) are outside these two paths.

Choose one full S exterior side e of length a. In the fully synchronized selected straight skeleton, every internal refined subsegment has a whole opposite twin, so follow e's actual whole-carrier path to its distinct exterior partner, transporting both endpoints together. Both endpoint slot traces stay in their original S-tip path components. No T exterior interval can be the terminal partner, since every T exterior interval has a T-tip endpoint in Y and there are no extra exterior cuts. Among S exterior intervals only the opposite whole side e' has length a. Thus the terminal is e'. The starting endpoints of e are in different S-tip path components: otherwise both endpoints of e' would also belong to that same path, giving four distinct degree-one sites in a path.

For each endpoint trace consider its first nonordinary arrival after starting at the S tip. It exists no later than the terminal endpoint. Until then actual ordinary two-owner germ equality preserves two-straightness and selected membership, and complements the sector to 2pi; congruence preserves the angle. Any ordinary added flat cut has angle pi and cannot be such an arrival of angle pi/2 or 3pi/2. Each first nonordinary arrival has sector pi/2 in T or 3pi/2 in S. It cannot be a degree-three site (all such are in other components), an S exterior site (sector too large), or a T tip (wrong angle). It must be a single-port T open-side junction. The transported length-a refined segment is internal there, its other actual local germ is the outer side, and the sector is pi/2. Thus it is an actual inward normal segment of length a rooted on that T side.

The two first arrivals are in different physical junctions since the endpoint traces stay in distinct D' components. Since T has one junction per side, the normals are rooted on different sides. R4 §4.4's inward-normal crossing lemma applies: 3a>2sqrt(3) (a<3/2). Their relative interiors cross in int T, forbidden by the actual two-cut local incidence (at most three interior germs). This contradiction applies to both rank profiles.

Therefore, in every hypothetical fully synchronized diagram:

    beta_Y=0,   beta_H<=1 for every component H.             (R)

In particular all T tips lie in a single EXTERIOR ENDPOINT CLASS, since a tree's ribbon neighborhood has one boundary circuit, and that component meets exterior flags. This is stronger than lying in a single corner-graph component. For all remaining unicyclic components the number of degree-three sites equals their number of degree-one sites. At most two degree-three sites are available outside Y, and thus at most two degree-one sites can belong to unicyclic components in total.

This extends the no-pass rank elimination of R5 §7 to the whole synchronized diagram and avoids an unjustified assumption that all branch sites in the tight budget are interior triples: double exterior ports are also degree three and the argument excludes them from the two endpoint path components.

## 2. Positive rank visibility after synchronization

If every refined exterior flag were in a tree component, then both slots of every leaf-containing retained occurrence path would be in tree components. Both slots of every closed retained occurrence cycle would be in non-tree components (the nonbacktracking multigraph slot-walk lemma; a possible endpoint exchange is handled by going around twice). Hence the tree property is constant between the two endpoint slots of any retained arc. Adjacent arcs at an intrinsic corner share a D' component. Propagate around each owner boundary from its triangle-tip exterior arc. All components would be trees. Every W arc is in a closed occurrence cycle, so none exists. The resulting actual diagram is straight; tree incidence equations force every shifted angle to be an integer multiple of pi/6 by summing on one side of each tree edge, and the whole local planar incidence graph propagates these rational directions. Every piece motion has rational-angle matrix in the corresponding frame. The projected determinant argument (see FOLLOWUP-05-SPLICE.md) contradicts equal exterior area over a totally real coefficient field.

Thus at least one unicyclic component is visible on a refined exterior flag. This uses the same mathematical idea as R5 positive-rank visibility, but after synchronization the internal leaf/run exceptions are absent and (R) gives its exact rank. No new finite evaluation is claimed.

## 3. A planar exterior neighborhood forces both exterior mixing and self-pairing to be localized

Assume all exterior return words preserve orientation and their neighborhood N from FOLLOWUP-04-ENDPOINT-SURFACE.md is planar, i.e. Euler genus zero. In a sphere obtained by capping the boundary circles of N, the spine consisting of the two cap vertices and the m return edges is a cellular embedded multigraph. Its faces correspond to the exterior endpoint classes (the boundary circuits of N); the cyclic order of edge ends at the T vertex is the true positive exterior order, and the S order is the negative exterior order.

By (R) all three T tips lie in one such class/face. Consider any T-T loop edge of the spine. Its core, with its two endpoint radii inside the T disk, is a simple closed curve in this sphere. The two arcs of the T disk boundary between its attachment intervals lie on different sides. The endpoint gaps at T tips on those two arcs would lie in different faces, since a path in the complement of the spine cannot cross that closed curve. If the two paired T intervals lie on different T sides, each arc contains at least one T tip. This contradicts their being in one face. Hence every T-T pair is on the SAME T side.

Similarly take any two distinct T-S edges. Their union with vertex radii is a simple closed curve (two parallel graph edges between the two distinct vertices). At T it separates the two cyclic arcs between their attachment intervals, with the same separation of adjacent tip gaps. If their T intervals lie on different sides, each arc contains a T tip, impossible. Therefore ALL T-S return intervals are contained in a single T side. A positive-length T-S pair exists, so the side is defined even if there is only one cross pair.

Consequently the other two T sides are completely paired internally, with reversed positive order because the ambient transports preserve orientation. This gives at least two same-side reversed interval pairs, a strong Half-type conclusion. The total T-S length is <=2. No claim that this alone is inconsistent with the remaining actual geometry is made. The theorem uses rank elimination to guarantee the single T endpoint class; it is not inferred merely from the previous genus bound or the older (unrefined) Half event.

## 4. Relation to the remaining proof

For the remaining mixed finite-rotation family whose order n is divisible by 24, FOLLOWUP-05-SPLICE.md proves N planar using the isotropic graph-cohomology argument. Thus that entire subfamily has its exterior mixing confined to a single T side and its two other sides fully self-paired. The same planar conclusion applies to any uniform-sign remaining group with planar N. The genus-one exterior-neighborhood case and the possibility of planar actual geometric self-pairs are not completely eliminated here.

The small actual rank budget and the seven-row refined metric will be useful for a direct proof that ALL-preserving exterior transport is impossible. This last statement is the single remaining geometric target of the splice; no enumeration was performed in this file.
