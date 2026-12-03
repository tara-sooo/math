# B7.7 — Exact angle-tree pruning and the unique all-six-corner hexagon skeleton

2026-12-03 JST. Continuation after the B7 README and scripts were already persisted. Independent result, no external dissection theorem, reflex cutoff, source import, or Lean claim. Inputs and original source ledger in sibling README.md (blob 3265098d0016fb8003f3f989f38542ad06a703a2), profiles.py 28b3d08107595d3aa7a9eb2bd0c99bead297741a, bounds.py 9e1819fb144878c8c3cf1ac2e9747c5d768043. Use A23/A24 at d3d7692a8df7eeca4dc578bfd78153637173f043 and B6 tree methods. Relevant sixth-round notes of A–F and the integrator were retrieved in the preceding work. The additional check below strengthens B7.3–5; do not mistake a surviving abstract tree for a realization.

## 1. A general integer signed-angle test for exceptional trees

For a true material corner at vertex v, use f=1-alpha/pi, so -1<f<1 and f!=0. Let sigma_v=+1 in the source placement P and -1 in the square placement S. The signed outgoing flow is sigma_v f. Each material link connects opposite placements with the same material angle, so the outgoing signed flows at its ends are negatives. Ordinary degree-two interior vertices have zero divergence. Thus suppressing any chain of ordinary bends preserves the outgoing flow at its ends with opposite signs, even for compressed links joining vertices of the same placement. If the component is a tree, the flow along any compressed edge is the sum of signed divergence weights on one side of its cut, with the sign fixed by the direction. It is not a free angle variable. This uses the actual true-corner graph with flat sectors omitted, and does not require the entire graph to be a tree.

Use D=lcm(n,2) to scale to integers. Each exceptional vertex type records (degree, scaled signed divergence, sigma, number of negative local f). For a source or square target corner with inward valence r, the degree is r+1 and weight is sigma*D*(r+2/n_X). At a noncorner root of valence r the degree is r+1, weight sigma*D*r. At an interior junction of valence 3 the degree is 3 and weight sigma*D; an interior flat has degree 2 and the same weight. All weights are integral. Convex sectors mean f>0; reflex sectors mean f<0. All vertex types have zero negative local f except reflex junctions, which have one. Boundary corners (split or unsplit), boundary roots and true sectors at a flat are strictly convex.

Consider any subtree with an attachment to its parent. Write its type multiset as c, W(c) for the sum of scaled signed weights, H(c)=sum(deg-2) over its vertices. Its attachment flow toward the parent is W(c), so 0<|W(c)|<D and H(c)=-1. Choose its root vertex type of degree d, remove it, and partition the remaining multiset into d-1 nonempty child subtrees. The outgoing flows at the root toward its children are -W(c_i), while the outgoing flow to its parent is W(c). Require every such value to have nonzero magnitude <D and, after multiplication by the root's sigma, exactly the prescribed number of negative signs. Recurse on the child multisets. An empty child is not allowed (its weight zero fails the strict test). Because k=3, d<=3, hence at most two children. Memoize by multiset, allowing identical types to be exchanged. Root a full tree at any leaf (necessarily an unsplit target corner), whose prescribed positive local f and total tree divergence zero ensure its angle is correct; test the remaining attached subtree. This recursion strictly reduces the multiset cardinality. The degree condition and signed divergence equations ensure the local angle sums. Actual compressed tree gives one recursively admissible decomposition regardless of the number of original ordinary bends; hence failure proves no actual tree component has that inventory. Conversely acceptance constructs an abstract angle/degree tree, not an isometric dissection, not an actual common ordered side-flag assignment, and not a bounded affine word. We do not use the converse for physical geometry.

At greater valence the same recurrence is valid with d-1 children instead of <=2. It retains the sign condition for a unique reflex sector, or zero negative signs for all-convex and true sectors at flats. Apply only to a component of cycle rank zero (or an actual attached acyclic subtree cut off by a bridge with its known weights). Do not discard free flows on cyclic components or infer all actual material angles rational from exceptional tree angles. Pure ordinary cycles may contain arbitrary irrational angles and are not removed from other constraints.

## 2. Executed pruning, coverage and independent regression

tree_angles.py calls profiles.py on all three n. It first applies the proved B7.3 removal of 16 hexagon profiles; then rejects a profile iff at least one known corner-bearing tree fails the recurrence. Corner-free aggregate inventories and corner-bearing cyclic components are unchanged. Counts:
- n=5: 192 before, 68 rejected, 124 after.
- n=6: 859 originally, 16 removed by B7.3, 843 before the new recurrence, 294 rejected, 549 after (548 with two t=3 source components, one with t=6).
- n=8: 164 before, 51 rejected, 113 after.
All counts are abstract necessary inventory profiles, not physical dissections. The maxima in B7.5 remain unchanged. Exact retained counts per component multiset and F=0..4 are printed by the script:
  n=5
  ((0,2),(0,2),(5,0))       21 36 15 2 0
  ((0,2),(5,2))             25 22  3 0 0
  n=6
  ((0,2),(0,2),(3,0),(3,0)) 57 79 76 20 2
  ((0,2),(0,2),(6,0))        0  0  1  0 0
  ((0,2),(3,0),(3,2))       84 114 32 0 0
  ((3,0),(3,4))             24 11 0 0 0
  ((3,2),(3,2))             40  9 0 0 0
  n=8
  ((0,2),(0,2),(4,0),(4,0)) 3 2 1 0 0
  ((0,2),(2,1),(2,1),(4,0)) 12 25 9 0 0
  ((2,1),(2,1),(2,1),(2,1)) 9 14 10 0 0
  ((2,1),(2,1),(4,2))       12 0 0 0 0
  ((2,1),(2,3),(4,0))       16 0 0 0 0

check_tree_angles.py is an independent topology enumeration for every distinct tree inventory with <=7 exceptional vertices in the three original profile sets (61 tests). Enumerate every labelled tree of that degree sequence using all distinct permutations of its Prüfer sequence multiset (each vertex appears degree-1 times). Recover actual adjacency, calculate flows by recursively summing vertex weights, check signs and magnitudes. The boolean results agree with the dynamic program in all 61 inventories. It also enumerates the two remaining all-six-source-corner hexagon Y inventories with ten exceptional vertices: 8!/(2!2!)=10080 Prüfer sequences each. Results respectively zero and 24 labelled trees, with one unlabelled type when vertex labels of identical type are ignored. The adjacency of every retained tree is checked against the direct structural description below. No arbitrary cutoff was used in the dynamic program; the <=7 bound is ONLY for this separate regression, plus the explicit ten-vertex check. verify_profiles.py additionally verifies the original 18 single-source-component records' structural inventory certificates and all five-color possibilities of the one-flat terminal parity test. The latter is a secondary check; README's direct odd-five-YY-terminal argument already suffices.

## 3. Direct paper proof: only one of the two hexagon inventories survives, and its compressed Y is forced

Use B7.3. P is the unit-square-equal-area regular hexagon of side b, exactly two P flats (one in each S-only path), no S flat. Y contains all six P corners, no S corners, is a tree, and contains two simple split P corners, four unsplit P corners, and all S resources. Thus Y has two S open-side roots on opposite sides. The two previous possible S inventories were (one simple root, one boundary fork, one all-convex interior triple) or (two simple roots, one all-convex triple, one reflex triple).

All true angles in Y are multiples of pi/3 by the bridge flow formula, since the signed weights are integral multiples of 1/3. No true angle equals pi. Use magnitudes |f| (with f=1-alpha/pi), constant along any compressed edge. The four unsplit P leaves have angle 2pi/3, magnitude 1/3. Each split P corner has two angles pi/3, both magnitude 2/3. The S all-convex triple has three angles 2pi/3, all magnitude 1/3. An S simple root has two angles pi/3 and 2pi/3, one magnitude 2/3 and one 1/3. It is a converter. The S boundary fork, if present, has three angles pi/3, all magnitude 2/3. Delete that fork from the tree. Each of its three branches contains a leaf, hence must encounter an exceptional vertex changing magnitude from 2/3 to 1/3. The two split P vertices do not change magnitude, and the all-convex triple has only magnitude-1/3 edges. Only the single S simple root could be such a converter, and cannot occur in three disjoint branches. Contradiction. This closes the S boundary-fork inventory without computation.

The remaining S reflex triple has angles pi/3, pi/3, 4pi/3: its negative local f is -1/3, the other two +2/3 (a larger reflex angle leaves insufficient positive convex angle). Write R for that reflex triple and C for the all-convex triple. Each of the two magnitude-2/3 arms from R must traverse a different S simple root before reaching a magnitude-1/3 edge. Before that converter the only available other vertices are the two P split corners. A direct compressed R-to-root edge would join two S convex sectors of angle pi/3, impossible since same-placement compressed links complement to 2pi. Both arms therefore pass through at least one P split corner. Exactly two are available, so each passes through exactly one. After the converter the positive magnitude-1/3 outgoing end at the S root must connect to a P leaf: no P split corner remains unused, all remaining S convex sectors cannot connect to another S convex sector, and the R reflex sector would close a cycle. R's reflex magnitude-1/3 edge must connect to an S convex magnitude-1/3 end (the only exceptional reflex sector is R's; cross-placement requires equal angles). The two S roots already lie in the R arms, so it goes directly to C. C's remaining two convex ends connect to the remaining two P leaves.

The forced exceptional tree is consequently:
    P leaf -- S root -- P split -- R -- C -- P leaf
                                   |    |
                             P split  P leaf
                                   |
                                S root
                                   |
                                 P leaf
Here R--C is a same-placement compressed link (even number of original material links); all others are cross-placement compressed links (odd). Diagram specifies only exceptional adjacency. Any finite number of intervening ordinary bends consistent with the parity is allowed; there are also the two S-only paths through P flats, and unrestricted corner-free pure cycles. This is an exact remaining combinatorial type, not a proof of physical existence or impossibility. B7.2 terminal demands/capacity, B7.3 length-1 disk obstruction and actual partial-sharing residual constraints still apply. If both whole square sides mate, the long sides are distinct, each one end in Y and the other in the opposite S-only path (or the special alternatives already excluded in B7.3), and L1+L2=1+t with L_i<1; if the whole sides mate partial terminals, two distinct long sides are required. No claim to close those remaining metric cases. The larger t=3+t=3 branch remains open.

## 4. Verification, persistence, and next interface

Run in B/round-07 with assertions enabled:
    python3 verify_profiles.py > verify.log
    python3 tree_angles.py > tree_angles.log
    python3 check_tree_angles.py > check_tree_angles.log
All three actually ran to completion, no assertion failure. Standard library only. Remote original profiles.py and bounds.py re-read and their blob hashes match executed local files. New files committed and read back with exact content; matched local git hash-object:
- verify_profiles.py 7fcfedd0cb8efa6986ab12fc922825a04cc3795c, blob f540f14bb5eb486272589ea60fce14ee25c756cd.
- tree_angles.py fab67eca1ec8ddb4e4f9292e5f63919bac708bcc, blob 3e69084e53d16b76cc9b2f1ccab4d61d45eee0a6.
- check_tree_angles.py 5d290ce649ec34f9ef183438bd18f6b819f39fa6, blob 1227762e0a818a02598b05b09f6cfb557ef4d104.
Regenerable local log digests (not remote blob locators): verify.log 0b45cd2f0b2808cebb53798be6886613fdbf82fa, tree_angles.log 2411de5d92986def50e79fdd0f86ee56aefdfbe2, check_tree_angles.log 5211bdf6aa595d89eef10b99669e2e3e2aae5e79.

Next apply actual terminal length and color/endpoint demands to the one forced all-six-corner hexagon tree with its two flat-bearing paths, and to tree-containing t3+t3 profiles. Pentagon and octagon have the same exact finite tree-inventory interface with cyclic components left unaltered. All of B7, including the general lower-bound audit, is independent of the external triangle and bounded-reflex hexagon proofs; no new external-dependent theorem. No Lean validation, no full n5/n6/n8 three-piece exclusion or new upper bound, no shared branch/CI changes. The supplement supersedes the README's count of two retained single-component hexagon inventories (now one), not the underlying B7.3 length proof.
