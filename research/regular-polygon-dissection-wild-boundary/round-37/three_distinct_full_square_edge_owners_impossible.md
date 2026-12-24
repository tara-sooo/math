# Three distinct whole square sides cannot be carried by three distinct materials

**Full exclusion of this geometric stratum.** Let a three-core compact dissection of an area-one equilateral triangle and the unit square have arbitrary independent Euclidean motions, possibly orientation reversing, with the unrestricted boundary hypotheses of the problem. It is impossible that three distinct square edges are each contained, endpoints included, in different respective actual closed materials. In particular the three-edge chain of [the true square rim dichotomy](actual_square_rim_dominoes.md) is impossible. Neither an exclusive whole side nor a chain of two distinct owners alone is eliminated here, and the assertion about all different regular polygons is not proved.

## 1. Classification and geometry retained

The four true corners are indexed cyclically. No material can own diagonal corners, including when its own triangle tip lands at a corner (the aperture, finite opposite cutoff and genuine tip sector proof is in §2 of the rim dichotomy). Thus of our three consecutive distinct edges, the outer endpoints are exclusive to their incident owner; the two intermediate endpoints have precisely the two adjacent edge labels. Relabel the picture as bottom (slot 0), left (slot 1), right (slot 2). The top left and top right corners are exclusive to 1 and 2. On the top edge there is a genuine common 1–2 switch with closed arms to these respective corners, because the three true rim traces are connected and 0 cannot reach the top edge without owning an opposite corner. For each of the three triangle sides the endpoint labels have true closed arms to a common switch, by connected rim traces and zero opposite contact (Round 37). We use no accessible endpoint on a shared rim segment unless proved so.

Write W_i for the inward triangle-tip bisector and n_i for the outward normal to the held square side. Define the signed heading by O_i W_i=Rot(delta_i)n_i. If the tip Y_i is not an endpoint of this held side, its orthogonal projection onto the side belongs to the closed segment, and when the distance is positive the projection ray lies in the 60-degree image cone, as the entire physical side does. A nonendpoint tip cannot lie in the relative interior of its own held side: the two opposite tangent directions would lie in the 60-degree source cone. At a normal projection coinciding with a side endpoint and Y_i not itself equal to it the same projected ray is available. Hence |delta_i|<=30 degrees. Otherwise the tip is exactly an endpoint. The full local 60-degree sector must fit in the square quadrant, and the held side leaves the tip as its boundary ray. The two alternatives are delta_i=+120 or -120 degrees. An endpoint is never both charts. Ordinary-chart checks allow real tangent limits and other types of tip contacts; they do not require all triangle tips to be in the open square.

The geometric model underlying the all-angle verifier, including its affine uncertain translations, true rim switches, two independent triangle/square triple points and intersection witnesses, is described in [the free-third proof](three_full_sides_two_headings_third_unrestricted.md). A proper transverse crossing of two actual supporting frontier segments forces both inward tails to be bad and their closed endpoints to lie in the opposing material: see [the crossing lemma](three_true_side_crossing_graph_is_a_matching.md). For the three full bars one common crossing pair can be chosen, with all other proper crossings prohibited; if no bar crosses, **every** pair choice covers the pose. All nonproper contacts are included by weak same-side inequalities. Similarly the six transported source arms satisfy the weak noncrossing disjunction or (only if hands differ) the necessary entering-root inequalities. The top exclusive corners cannot lie on their own inward bad tails.

## 2. All ordinary headings, translations and signs

The [fixed interval program](https://github.com/tara-sooo/math/blob/a013861aef9b3102c7df0efed72ac8f6e66efa75/research/regular-polygon-dissection-wild-boundary/round-37/check_three_full_sides_all_angle_interval_dag.mjs) uses three halfangles t_i=tan(delta_i/2) each in [-0.268,0.268], enclosing the entire ordinary range (2-sqrt(3)<0.268). The motions are not sampled. For each of 8 determinant signatures and each of 3 possible crossing pairs, the closed product interval is subdivided exhaustively. For fixed angular boxes all remaining pose variables are in unit cubes. The coefficients are obtained by an outward-rounded DAG at scale 10^6; both the mandatory coordinate contraction and every rejecting LP certificate use integer bounds. A floating LP serves only to propose a nonnegative rational multiplier or an exhaustive disjunction. If the rounded multiplier fails strict positivity on the entire cube, that certificate is discarded.

In addition to the previously recorded physical arm constraints, in the source each small triangle homothetic to the host at v_i, ratio 1/16, really belongs to material i. Each of its points is at least 15L/16 from each other tip, exceeding the square diameter sqrt(2) since L=2/3^(1/4) and 4*15^4>3*16^4. Its ordinary interior belongs to the open material. These triangles stay in the square after transport, have disjoint interiors, and no other closed material's true rim arm enters their ordinary interiors. For two convex triangles, separating axes are their six edge normals; for one triangle and a segment the three facet axes and the segment's normal (either sign) suffice. This is the elementary polygonal separation argument applied only to known **protected subsets**, not to the shapes of the materials. Degenerate arm endpoints and tangencies are retained. In particular no finite perimeter, rectifiable actual seam, measurably disjoint closed pieces, or polygonal dissection assumption is introduced.

Reproduce with `node check_three_full_sides_all_angle_interval_dag.mjs all all all ordinary`. The [24-row table](https://github.com/tara-sooo/math/blob/0fb248f0f42cab2516b2f901167de149ba7b09dd/research/regular-polygon-dissection-wild-boundary/round-37/three_full_sides_all_ordinary_24_rows.txt) totals **203,914 angular nodes; 101,969 terminal exclusions; 2,601,448 LP visits; depth at most 20; 1,841 preliminary contractions; zero unresolved; exit 0**. Every row satisfies nodes=2*leaves-1. This is all three ordinary angular ranges, not the older two restricted angular bands.

## 3. The exact tip-at-owned-endpoint poses

There cannot be two different tip landings on the square rim; in particular the multi-endpoint charts do not occur. An exclusive square corner cannot be the landing of the tip of its own owner (the true square 90-degree germ is not covered by its 60-degree sector). Hence an exceptional landing is at one of the two intermediate shared corners. Normalize the diamond or square so that it is A, the tip wedge rests on AB, the true side held by this tip label. There are two cases.

* The tip label held the **middle** of the three square sides. Then its two foreign labels really hold AD and BC. The two foreign tip cones count exactly these pairs: they both contain their two named nonapex corners, and cannot contain opposite corners. In the standard genuine corner incidence checker this is mode 4, unordered foreign codes {11,9}. All 64 determinant/macroroots in this mode were eliminated already. See [the documented mode-4 transfer and source table](actual_self_symmetries_and_full_side_tip.md). No self-symmetry is being assumed: the mode-4 certificate uses the actual foreign edges directly.
* The tip label held an **outer** of the three edges, so after that normalization the other two true whole edges are DA and CD. Label 1 has C,D and label 2 has D,A. These are the counted cone pairs {10,11}, mode 2. The two other source tips are interior (at most one rim tip). No additional count can occur because opposite nonapex target corners subtend at least 90 degrees. The established broad corner computation in [the 319-macroroot table](https://github.com/tara-sooo/math/blob/dad7898f72ba11fc26004b657975841e19a77243/research/regular-polygon-dissection-wild-boundary/round-37/one_corner_expanded_319_macroshards.txt) and [the d10 supplement](one_corner_last_macro_17_of_24.txt) has only seven possibly outstanding d10 boxes, all mode 2, all-direct in the old chart. We enclose even the subsequently closed (97,491) to avoid depending on that improvement. Only when **both** foreign labels physically own D is the following program used.

## 4. One certified enclosing product for every one of the seven remaining boxes

The [fixed extractor](https://github.com/tara-sooo/math/blob/58d0b55840952901e5099fde81ba9b650a47dae9/research/regular-polygon-dissection-wild-boundary/round-37/extract_three_side_corner_mode2_d17_boxes.cpp) uses only the original header at [077966d7](https://github.com/tara-sooo/math/blob/077966d721500b96a007e735a8cf4e0d8cefdcfc/research/regular-polygon-dissection-wild-boundary/round-37/check_square_closed_apices.cpp). At depth below 7 it applies the one original contraction. After the d7 selector it applies the original two contractions (the second originally inside valid), with exactly the same longest-coordinate split, tie-breaking and low-order route bits. The original intermediate tests only *prune*; omitting them cannot lose a candidate. The extractor stops immediately after contraction at d17. Run

```sh
g++ -O2 -std=c++17 extract_three_side_corner_mode2_d17_boxes.cpp -o d17
for p in 97:491 97:495 97:235 97:239 97:1007 105:235 97:747; do
  ./d17 2 0 "${p%:*}" 128 10 "${p#*:}"
done
node check_three_full_sides_special_mode2_interval_dag.mjs
```

The [fixed corner verifier](https://github.com/tara-sooo/math/blob/189b98b19a74289e86b4011dd6aa996362dd137b/research/regular-polygon-dissection-wild-boundary/round-37/check_three_full_sides_special_mode2_interval_dag.mjs) includes **all 7 x 18 raw endpoint integers** and checks with integer squares that the following *single larger six-dimensional box* contains all their true two-ordinary-label coordinates.

| present slot | t=tan(delta/2) | first edge parameter a | second edge parameter b |
|---|---|---|---|
| 0 (old 2, bottom DA) | [.200861,.268050] | [.249900,.485355] | [-.000100,.250100] |
| 1 (old 1, left CD) | [.200861,.268050] | [.374900,.467522] | [-.000100,.625100] |

Here is the entire coordinate transfer. In the old circumradius-one diamond A=1, B=i, C=-1, D=-i, the similarity
[
T(x,y)=(1/2+(x+y)/2,\;1/2+(-x+y)/2)
]
preserves orientation and sends A,B,C,D respectively to bottom right, top right, top left, bottom left. Current slot 2 is old label 0, at bottom right with heading +120 degrees, on the right edge. Relabelling the old source triangle in the order (2,1,0) reverses its cyclic orientation, so an all-direct old box has all three signs negative here, i.e. signature 7. Both old foreign chart poles are the outward normals to their actual whole edges (codes 10 and 11), so the ordinary headings are not shifted in this conversion.

For clarity the old exact tilt at parameter v is rotation with halfangle t=v/sqrt(3). After scaling by 1/sqrt(2), the two boundary hits expressed in the local outward-normal frame are p=(1/2-a,1/2), q=(1/2-b,-1/2). If c=cos(delta),s=sin(delta), the old construction takes the source tip as the intersection of the two 60-degree wings through these marks. In the unrotated coordinates the first leg distance is the y-difference plus 1/sqrt(3) times the x-difference between Rot(-delta)p and Rot(-delta)q. Thus
[
 l=(c+s/\sqrt3)+(b-a)(-s+c/\sqrt3),\qquad
 X=\tfrac12-a-(\sqrt3 c/2-s/2)l,\quad
 Y=\tfrac12-(\sqrt3 s/2+c/2)l.
]
These are local coordinates of the **actual framed apex**, not arbitrary extra witness points. Converting by the outward normal gives the unit-square landing (1/2+Y,1/2-X) for current 0 and (1/2-X,1/2-Y) for current 1. For fixed headings these are affine in a,b; the previous full interval/Farkas proof therefore applies verbatim with the extra exact input equations. No estimated nominal apex coordinates enter the proof.

The outputs, ordered as permitted crossing pair, nodes, leaves, integer-tested LP visits, depth, direct contractions, unresolved, residue, are:

```text
0 577 289 3211 10 18 0 []
1 577 289 2669 10 18 0 []
2 577 289 2669 10 18 0 []
```

This is **all three crossing modes** over the entire enclosing table, not just an instance where the two special bars happen to cross in a diagram. In particular it DOES NOT assume that D is shared in every genuine corner pose: D's double ownership follows from the three-edge hypothesis of the theorem. Only the intersection of the old remaining corner pose set with that hypothesis is closed. Combined with sections 2 and 3 this finishes the theorem.

## Scope and next step

The exact two remaining structural alternatives are a whole true square side exclusively in one label including both its endpoints, or a chain of two distinct full edge owners with exclusive outer corners and a third exclusive corner. These alternatives are necessary, not sufficient, and a particular assignment can satisfy more than one condition. The current certificate cannot be applied merely because the bounding masks contain three edges. A separate start toward the adjacent two-edge case uses six inverse rim arms rooted at its three actual exclusive square corners, but that whole new case is not claimed here. The general pair with both side counts at least four is also not disposed of.

For external primary-source hypotheses and their distinction from the compact-piece question see [the proof transfer audit](global_external_scope_and_proof_transfer.md). No earlier polygonal-only lower bound is substituted for this certificate.
