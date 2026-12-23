# All six full physical rim traces are connected; both triple contacts are interior

**Triangle–square theorem.** In every putative three-core dissection of an equilateral triangle and an equal-area square by arbitrary independent isometries, \(A_i^H\cap\partial H\) is one proper closed nondegenerate arc for each of the three physical labels and each of the two tags. The actual threefold continuum \(K_H=\bigcap_i A_i^H\) is at positive distance from the true rim in **both** tags. These are the actual closed core traces, not just a continuous three-arc *choice* of labels, and not just a statement about threefold bad points.

Here the source assertion follows from [no actual opposite contact](triangle_square_all_actual_opposite_contacts_excluded.md), [the six arms](triangle_square_physical_source_arms.md), and [the compact contact ledger](../round-14/finite_contact_ledger.md). The square assertion is new. It does not follow from three nonempty geometric or physical exclusive arcs alone. The proof below covers all square placements, including a single true-corner or ordinary tangent landing. There is no extra boundary regularity assumption.

## 1. Reducing a split to one infinite cone, one real bar, and a captured label

If a square trace splits, call its label 1. By [the infinite-cone capture lemma, §1](split_rim_captures_a_whole_foreign_material.md), after choosing names 0,2 for the other labels,
\[
   A_0^Q\subset C_1,\qquad Q^\circ\setminus C_1\subset U_2^Q,\qquad
   Q\subset C_1\cup f_2S.                                      \tag{1}
\]
Here \(C_1\) is the **infinite** \(60^\circ\) cone at \(Y_1=f_1v_1\), not the finite triangle \(f_1 S\). Indeed the complement of \(A_1^Q\) in \(Q^\circ\) is the disjoint union of the two other open interiors. The rear of that cone in the square interior is nonempty and connected: the local angle complement at its apex is one interval of \(300^\circ\), \(120^\circ\), or \(30^\circ\) for an interior, an ordinary tangent, or a corner tangent, respectively; radial contraction within the convex host gives the conclusion. The [true-rim tangency theorem](square_rim_tip_must_be_tangent.md) supplies tangency at a rim apex. Regular closure now gives (1). In general (1) does **not** give \(A_0^Q\subset f_1S\); the possible forward cap is explicitly retained.

All four true square corners have a **nonapex** donor among \(C_1,f_2 S\). If the corner is \(Y_1\), its \(90^\circ\) sector has a nonempty part outside \(C_1\) and label 2 contains the corner by closure. If it is \(Y_2\), the part missed by slot 2's own \(60^\circ\) cone forces incidence in \(C_1\). The relevant foreign apex is different by the [distinct-tip theorem](square_coincident_tips_excluded.md). A cone with apex in \(Q\) cannot contain opposite nonapex square corners, as they subtend at least \(90^\circ\). Therefore each donor counts a different adjacent pair; the two corners of donor 2 are both in its **finite** triangle. The two corners of donor 1 need be only in its **infinite** cone.

If \(C_1\) counts \(z_0,z_1\), then in the opposite true square side \([z_2,z_3]\) at most an isolated own apex can lie in \(C_1\). To check this, take the arc on the squaredisk rim reached by the two far forward exits. Its directions occur in cyclic order as seen from the apex, so visiting the relative interior of the opposite side as well as \(z_0,z_1\) would count a third nonapex corner. At a boundary apex the only extra possibility is a supporting extension along its true side back toward the apex. If that extension has positive length on the opposite side, its far endpoint is an additional nonapex corner of that side; an isolated apex contributes no interval. An apex equal to either endpoint of the opposite side has the same interpretation: its forward ray along that side, if any, reaches the other endpoint. Equivalently use the far-exit/extension classification in [R37 closed apices, §1](square_all_apices_count_nonapex_corners.md). Thus (1) and closedness force
\[
                        [z_2,z_3]\subset A_2^Q .                 \tag{2}
\]
The interval need not be tested as exclusive, and no ownership of the other three true sides is assumed.

## 2. Exact all-pose certificate

The fixed [checker](check_all_split_square_traces.cpp) is **503ac51599f1ab5dc55a36805378f49748f7ed2b**, blob **6be798a3faa07e5e0e6f3e515179f1490372758d**. It uses the same square-circumradius-one chart and integer error bounds as the [original verified nine-variable calculation](square_all_labels_exclusive_rim.md). The two angular masks have charts 8,10. **Only label 2** has finite-base corner inequalities. Each connecting-side geometric width is required of the two donors of (1), with the original safe supporting-leg expansion. Only 2's true bar (2) is required physically. There is no true color test on any sample of the connecting sides. We retain the six physical source arms and the general local competing-label test from the same checker.

There are three modifications to the local geometric and transport checks:

* For an interior target probe \(q\), a miss of both donors of (1) uses both original source side rows through \(v_1\), but **not the opposite base row**, at \(f_1^{-1}q\); the full triangle is used at \(f_2^{-1}q\). In normalized source coordinates the cone margin is \(R/2+\min(E_0\cdot x,E_2\cdot x)\). Here labels start with 0, and \(E_i\) is the unit radial source vertex direction. The extra coordinate pad makes only strict misses decisive.
* At any potential target site of label 0, additionally exclude 0 when \(f_1^{-1}q\) lies strictly outside this infinite cone in label-1 source coordinates. At a source input of label 0 the corresponding condition is tested at \(f_1^{-1}f_0x\). The propagated uncertainty is at most the known site's input radius plus one, respectively two, full motion errors and two, respectively three, numerical pads. This uses the isometries' one-Lipschitz property. One need only estimate the motions on the exact input host for an eligible candidate. If its nominal center is just outside the host, compare to the exact eligible point first and then use the nominal isometry's unit Lipschitz constant. Applying these extra misses to a competing 0 in the existing recursive demand test is valid by the whole **physical** capture in (1).
* Apply that same one-step target-side check to the images of compulsory triangular arms of label 0. A missed capture at an actual arm point directly contradicts (1). Competing-label certificates for an actual closed arm or true bar give contradictions on open neighborhoods and use regular closure, with no assumption about the area of the frontier.

The 0-cone has at least one nonapex corner by the [prior all-apex result](square_all_apices_count_nonapex_corners.md). Keeping distinguished donor roles 1 and 2, the square reflection \(z_j\mapsto z_{1-j}\) preserves each of their side pairs. It exchanges singleton types \(0,1\) and \(2,3\), and exchanges the two intervening-side pair types while fixing the two donor-side pair types. The complete chart representatives for slot 0 are therefore **4,6,8,9,10**. Reflections change determinant signs but all eight words are enumerated. Either of the distinguished slots may have the one positive upper or lower tangent extension; use all five primary flag choices by the [at-most-one-rim-apex result](triangle_square_at_most_one_rim_apex.md). The slot-0 cone is unrestricted on its entire closed chart: none of the two-donor width inequalities asks it to supply a connecting-side extension. Hence \(5\cdot 5\cdot8=200\) continuous root boxes cover this hypothetical split, without restricting the arrangement of actual corner owners or assuming geometric zero-opposite incidence.

Reproduce on a C++17 compiler:

~~~sh
g++ -std=c++17 -O3 check_all_split_square_traces.cpp -o c
for flags in '0 0' '0 1' '0 2' '1 0' '2 0'; do
  set -- $flags
  for chart in 4 6 8 9 10; do for sign in 0 1 2 3 4 5 6 7; do
    ./c "$sign" "$chart" "$1" "$2" 0 1 || exit 1
  done; done
done
~~~

[All 200 complete rows](all_split_square_trace_200_runs.txt) are fixed at **7bcece889334528e759e0cab2f19297300afeeb3**, blob **31552735f08e6c3c872cb4f447fa3636c4426ff3**. The fixed code was freshly compiled and ran all roots with exit zero: **26,107,944 visits**, **1,467,218** geometric rejects and **11,586,854** remaining terminal rejects, maximum depth **47**, **zero unresolved**. Every row satisfies visits+1=twice its terminal rejects and covers its full level-seven partition. Source and table were read back at fixed commits and at the research branch.

## 3. What is now forced in both placements

All three \(r_i^Q=1\), and all three \(r_i^S=1\) as noted above. By [R14 §2](../round-14/finite_contact_ledger.md), the number of components of \(K_H\cap\partial H\) is \(\sum_i r_i^H-\sum_i e_i^H\), where each \(e_i^H=1\) is the number of components of the exclusive rim locus. Thus neither physical triple meets the true rim. The statement is a *per-realization* strict distance by compactness, not a pose-uniform distance or an effective lower bound on it.

In particular, **in both hosts** the full true rim consists of the three exclusive open single-material arcs alternating with three disjoint closed pair overlap intervals \(I_{ij}=A_i^H\cap A_j^H\cap\partial H\) (singletons allowed). The published [irreducible bridge theorem](irreducible_pair_bridges_and_three_sided_access.md) now applies on both sides: each \(P_{ij}\) joins its own \(I_{ij}\) to the interior \(K_H\), irreducibly after collapsing the two distinguished ends. This does not say the bridges are arcs, nor that the triple is good, bad, connected in its bad subset, or measure zero. The physical triple is a continuum in each tag and [at least one is nondegenerate](full_orbits_recur_to_infinite_physical_triples.md). All six labels also have independently [geometrically forced true-side intervals](square_needs_all_three_finite_triangle_masks.md).

The main theorem remains open. This result removes **all genuinely split true-rim branches** of the unrestricted triangle–square problem; it does not remove the remaining configurations with three connected traces in each tag.
