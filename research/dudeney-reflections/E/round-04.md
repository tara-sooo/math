# E round 4 — kernel foundation repair and local B3 length certificates

2026-12-03 JST. Existing research/dudeney-reflections-E. Input synthesis dace6bc7dde0e4a58d646078647d4e1ee368990e, B3 paper 59c2ce34b24dcb22da0f38c4427db08d773b4448, E3 paper 92717455d68013b14a4f005ca4a526c4baa47738. No full dissection theorem.

## Actual Lean result and repair

Dedicated CI run 46996414406 (head 12b98764e25373a2e429137996adccb76ff26980, job 143876931702) compiled the first three E source files independently, but the second-round length_cut_sign proof failed with "constructor failed: target is not an inductive datatype": norm_num had already simplified the iff into an inequality in residual cases. It also flagged unused ho,hi in angle_scaled_cut under warningAsError. All other eleven axiom reports were [propext, Classical.choice, Quot.sound]. Fix 692446e843342b6227a943100e4854abbcd14cac removes the superfluous constructor and intro, and prefixes the unused assumptions. Dedicated run 46997598569 job 143881133027 completed SUCCESS, actual log contains all 12 reports with exactly [propext, Classical.choice, Quot.sound] and "Audited 12 axiom reports". Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6; resolved mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. This is a kernel check of the stated elementary lemmas, not of the physical-to-core bridge. The separate root RandomPascal workflow is irrelevant.

Run links:
https://github.com/tara-sooo/math/actions/runs/46996414406
https://github.com/tara-sooo/math/actions/runs/46997598569

## E4.1 — Three local inequalities replace every B3 layout I cut

Read B3's physical coverage, compressed VD skeleton and paired flag conditions. The two layouts and 104 survivors are as in B3.1. Independent condensed Python/C++ replay of the pinned generator/checker (same skeleton order, flags, cuts and printing) was executed in the container for both layouts. Output git blob hashes exactly reproduced B's reported 94702681265dfffcf41f0c62131e20121690d035 and aeb1840c87a74113faed8f306b56744e372dee00. Outputs preserved as b3-layout1.txt and b3-layout2.txt. Reproduction with the original pinned B code: generate.py at 44da38558ee9e0d5e6cfc75182401bdd4d710400, check_core.cpp at ea99843b93b6674a11f4087eeab67d7738ab1435 under B/round-03/; g++ -O3 -std=c++17 check_core.cpp -o check_core; python3 generate.py 1 | ./check_core, likewise 2. The output of this replay matches the original output digest; this does not formally check enumerator coverage. Direct arithmetic recheck of every matching, original closed cut and local certificate also executed; the 104 pairings give 26 distinct unordered row-incidence multisets.

For layout I index exterior terminal occurrences 0..11 exactly as B. Triangle sides contain terminals {0,1}, {2,3}, {4,5}. Square whole sides are single terminals 6,7,11, and the split side has three terminals 8,9,10. For positive actual lengths x_i, each triangle pair sums to 2, each whole square terminal equals a, split triple sums to a, and matched terminals have equal length. Every split length is <a, and the sum of any two distinct split lengths is <a because the third is positive.

Three directly checkable contradictory patterns:
1. A whole square terminal i is paired to a split square terminal p(i). Then a=x_i=x_p(i)<a.
2. Two whole square terminals i,j are paired to the two terminal occurrences of one triangle side. Then 2=x_p(i)+x_p(j)=2a>2 (a>1).
3. The two terminals i,j of one triangle side are paired to two distinct split-square terminals. Then 2=x_i+x_j=x_p(i)+x_p(j)<a<2.

Every one of the 104 distinct endpoint matchings has one of these local patterns, in priority order 68,20,16. This replaces all 104 general cut arguments, requiring only 1<a<2, not irrationality, a<4/3, the sign-stability theorem, double-cover graph, max-flow or generic cut arithmetic. There may be other feasible raw length matchings outside B's endpoint-surviving list; these three tests are necessary rejections, not a characterization of all raw matchings. In particular two whole square sides may match each other; do NOT reject that condition alone. The third test is needed for 16 records. No assertion that all geometries reduce to this B family.

B3LengthCertificates.lean gives the generic theorem local_certificate_reject and 104 concrete records (each original matching and one witness pair), with a kernel decide check of Valid for all Fin 104, and theorem all_listed_matchings_rejected. Its budgets are exactly the layout I seven side sums and positivity, paired equality. The theorem only excludes the listed records; the geometric forest-to-flags proof and 132,120,576 assignment completeness remain paper/computational obligations, not trusted Lean facts. At this commit new Lean file is submitted to dedicated CI; see separate actual run record before claiming kernel checking.

## Source bridge

The synthesis/context records the recovered exact upstream source via HTML rawLines at observed revision fad632af83f3720a53eeb3140142299ef4c8a61d, and Apache-2.0 license preserved at de25da55c3f909c8d2672079b9b6ade8922a7fb4/research/dudeney-reflections/upstream/LICENSE (blob d645695673349e3947e8e5ae42332d0ac3164cd7). NOTICE still unavailable. No upstream source copied here; use independently authored definitions when needed. Exact target remains OMA.S_oeis_a110312.main, n=3 only is a subgoal. Area/measure, four-piece witness, Nat infimum and no-flips formalization remain. No changes to shared root CI, no submission.
