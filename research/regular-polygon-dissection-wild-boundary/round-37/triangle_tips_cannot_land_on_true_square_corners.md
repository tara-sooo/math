# A true triangle tip cannot land on a true square corner

**Theorem (completed physical stratum).** In the arbitrary-compact three-core reduction for the equal-area equilateral triangle and square, **none of the three true triangle vertices is taken to a vertex of the true square by its own material isometry**. There is no assumption here about which materials hold the complete square sides, the value of any free angle, orientation preservation, regularity or length of the cuts, local connectedness, or their boundary measure. The result is for connected-interior regularized cores; it does not claim that the weaker fractional matching problem is impossible.

Together with [at most one boundary tip](triangle_square_at_most_one_rim_apex.md), [the actual tangent-leg theorem](square_rim_tip_must_be_tangent.md) and [the true two-material wedge theorem](every_square_rim_tip_is_a_two_material_wedge.md), the remaining tip placements are **three strictly interior tip images** or **one tip at a relative interior point of a square edge with one supporting triangle ray and exactly a \(60^\circ/120^\circ\) real wedge there, the other two tips strictly interior**. These remaining strata are not settled by this certificate.

## 1. No actual vertex or determinant signature is discarded

The triangle side exceeds the square diameter. Its three vertices are exclusive to different materials and a neighborhood of each source vertex is a full compulsory \(60^\circ\) material sector. Suppose the image of one such tip is a square corner \(A\). No other tip is on the square rim. The tangent-leg theorem makes one bounding ray coincide with a side. Normalize by dihedral symmetries and relabel so the corner is \(A\), the neighboring corner in the supported direction is \(B\), the diagonally opposite one \(C\), and the fourth \(D\). In the original unit-side coordinates the compulsory sector has angles \(0^\circ\) through \(60^\circ\) at \(A\). The anchored finite true triangle misses \(C\) by its opposite altitude cutoff, and \(D\) by aperture. All orientations of the three **individual** motions are still allowed. The square symmetries used here are not assumptions on where the other labels land.

By [the exact complementary-germ reduction](one_square_corner_exact_complementary_germs.md), one of the two other labels physically owns \(A\), and the other owns \(C\) exclusively. Indeed no \(60^\circ\) cone with an apex in the open square can contain both endpoints of a square diagonal. A foreign owner is necessary at \(A\) to fill the remaining \(30^\circ\), and at \(C\) by the finite cutoff of the anchored triangle. At least one of these foreign labels must physically own \(D\). To enumerate placements, retain *upper* foreign-corner lists of their infinite cones, allowing labels to own fewer corners than their lists. A listed pair is adjacent; the two opposite diagonal endpoints cannot both be listed. The other possible foreign corner in a cone at \(A\) or \(C\) is \(B\) or \(D\) but not both. Consequently the unordered lists of the two other labels, after relabelling, are
\[
 (\{A\},\{C,D\}),\quad(\{C\},\{D,A\}),\quad
 (\{C,D\},\{D,A\}),\quad
 (\{A,B\},\{C,D\}),\quad(\{B,C\},\{D,A\}).
\]
In the code \(A,B,C,D\) have indices \(0,1,2,3\), and the code of a consecutive list is four times its size plus its starting index. These are the five pairs \((4,10),(6,11),(10,11),(8,10),(9,11)\). A ray through a corner is allowed by the closed interval chart. At the **anchored** cone the nonapex vertices counted by its infinite cone are \(B,C\), not a declaration that its finite triangle contains \(C\). The anchored parameters are the closed enclosures in the [six-variable wrapper](https://github.com/tara-sooo/math/blob/8fe018332b7b12738b47e5da258de41c5bc01ed5/research/regular-polygon-dissection-wild-boundary/round-37/check_one_true_square_corner.cpp). The other two label headings and their translations are free in their three chart parameters each. All eight choices of the three determinants are present; the source dihedral symmetry permits swapping the two remaining source tips when matching the unordered list.

The underlying [closed-apex verifier](https://github.com/tara-sooo/math/blob/077966d721500b96a007e735a8cf4e0d8cefdcfc/research/regular-polygon-dissection-wild-boundary/round-37/check_square_closed_apices.cpp), the [continuous frontier words](check_one_corner_continuous_frontier_words.cpp), and the stronger intermediate cut variants registered in the second ledger below all use these same initial closed poses. In particular a box rejected by local geometric coverage or the old fractional checks is impossible also for an actual witness. Additional tests use the positive true wedges, actual connected rim traces, [absence of contacts with the opposite true triangle side](https://github.com/tara-sooo/math/commit/10ba47e4e8d8fa2ae0167165d51aa702bd8e85ff), or real labelled frontier requirements. The conclusion must **not** be promoted to absence of a fractional allocation in all these poses. The separate later theorem excluding [three distinct whole-side owners](three_distinct_full_square_edge_owners_impossible.md) is not needed anywhere in this proof.

## 2. A finite covering table and the final seven subregions

All the verifiers use a common degree-seven enumeration of \(128\) starting regions in each of the \(5\cdot8\) named side/handedness combinations. The eight primary jobs per combination select equal residues of their index \(j\) modulo eight. From there a job may specify \(j\) exactly, and then specify \(d\) more binary subdivision choices in the *low-order* bits of an integer \(b<2^d\). The cut variants use the same contractors, tie-breaking and longest-coordinate bisection until a whole region is rejected; optional earlier stops can only eliminate a whole ancestor of the specified branch. The original table documents the two appearances of the interval contractor. Forward/backward transfer tests and the new correlated checks do not narrow the selected input box. Thus a successful job covers every point in its routed closed region, even when a particular run has a whole-ancestor rejection before its requested stopping depth. Sharing an endpoint between closed boxes does not leave a gap. Do not sum their repeated prefix visits as distinct physical poses.

Use the following four disjoint ledgers for the logical covering calculation:

| Table | Fixed revision | rows | complete primary jobs after it |
|---|---|---:|---:|
| [Initial continuous verifier](one_corner_partial_306_shards.txt) | `c7aa5fa66dd886bc5b36ee7ae974ac29b0040bce` | 306 | 306/320 |
| [Stronger guards and subdivisions](one_corner_expanded_319_macroshards.txt) | `dad7898f72ba11fc26004b657975841e19a77243` | 152 | 319/320 |
| [Strictly finer private-chord checks](one_corner_last_macro_17_of_24.txt) | `9d1bb3fc39528ac6541757fe6f0c48b7a31a3358` | 17 | 319/320 |
| [Correlated frontier checks, final seven](one_corner_final_seven_affine_jet_regions.txt) | `dc091ef9c32813f5d40fb3be5eff2af0544827ce` | 10 | **320/320** |

The only primary job left by the second table was mode 2, signs 0, residue 1. Its outstanding seven-bit routes were \((j,b_7)=(97,107),(97,111),(105,107)\), each with eight refinements \(b_{10}=b_7+128u\). The third table covers seventeen of these twenty-four. Of the last seven, six were completed directly, and \((j,b_{10})=(97,235)\) was completed by all four children \(b_{12}=235+1024u,\ 0\le u<4\). All ten final jobs returned success and zero unresolved; 582,052 total recorded visits including repeated prefixes, maximum depth 42. An interrupted or timed-out attempt on an ancestor did not enter the proof. An earlier four-row status file overlaps this final table and must not be added as separate evidence.

The final verifier and its strict decision predicates, with the actual root marks and rigorous fixed-point allowance for shared pose parameters in repeated motion words, are [here](correlated_true_frontier_gates_for_a_corner.md). Its exact file is `check_corner_correlated_frontier_gates.cpp` at `8ad3b0e56a74cb4a3783aedf7cc32b6244c211e8`. The shared header is the unchanged revision `077966d721500b96a007e735a8cf4e0d8cefdcfc`. Both were compared with the files used for these runs (the former differs only in its first explanatory comment and the final newline). For the last 10 rows, a genuine frontier mark of its indicated material can neither have a neighborhood entirely missing that material nor lie in its open interior. No assumption that double geometric eligibility at \(D\) entails double *physical ownership* enters this check.

## 3. Replay

The small [coverage checker](check_complete_true_corner_coverage.py) verifies the four raw ledger formats, zero live counts, residue selectors, and the prefix-tree covering of all \(5\cdot8\cdot8\) jobs. It does not by itself validate the geometric predicates or regenerate the numerical rows. Run it from round-37 with the four tables above. To reproduce the ten final proof rows themselves, separately compile the indicated source and run:

~~~sh
g++ -std=c++17 -O3 check_corner_correlated_frontier_gates.cpp -o corner_jet
for key in 97:10:491 97:10:495 97:10:239 97:10:1007 105:10:235 97:10:747 97:12:235 97:12:1259 97:12:2283 97:12:3307; do
  IFS=: read -r j d b <<EOF
$key
EOF
  ./corner_jet 2 0 "$j" 128 "$d" "$b" || exit 1
done
python3 check_complete_true_corner_coverage.py
~~~

The earlier tables name their own source revisions; `argc` six optional integers selects only the stated branch. Completed numerical replay, validation of the finite covering, and audit of the mathematical reductions are distinct operations. This is a completed author certificate for the true-corner stratum, not a claim that an independent auditor has rerun all 485 stored rows. No Lean formalization of this stratum is asserted.