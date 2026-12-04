# Round 1 integration evidence

2026-12-04. Source histories preserved in octopus merge [f774427](https://github.com/tara-sooo/math/commit/f77442733993398561942d99831b696dfc6cc082). Exact role heads are the merge parents. Dedicated CI logs were retrieved and checked for the following results:

|Role|Commit|Dedicated run|Audited declarations|
|---|---|---|---:|
|alpha|895086b5be8410e89366eb83721dabf0be96bdb2|[47283310525](https://github.com/tara-sooo/math/actions/runs/47283310525) — success|824|
|beta|f37d3e10854894bf7533d0a93de4f23f29f052db|[47284239418](https://github.com/tara-sooo/math/actions/runs/47284239418) — success|1058|
|gamma|c350d014d873e5cdbff3871b6686f33ab7c9ae11|[47283010694](https://github.com/tara-sooo/math/actions/runs/47283010694) — success|888|
|delta|6ae3405ef3aac3a125cb0644c0f32149f8cd586b|[47284356413](https://github.com/tara-sooo/math/actions/runs/47284356413) — success|1198|
|epsilon|6666676259a22768e88a575032dd1bcd85dd5b95|[47286665271](https://github.com/tara-sooo/math/actions/runs/47286665271) — success|1043|
|zeta|f861f0910f1a0c7737cdd27aa54744f3db5e2d08|[47285373634](https://github.com/tara-sooo/math/actions/runs/47285373634) — success|1104|
|eta|a094a0c97edbfbe7f702008a75c5aac411705f10|[47285545412](https://github.com/tara-sooo/math/actions/runs/47285545412) — success|1014|

- Merge f77442733993398561942d99831b696dfc6cc082: run [47288841987](https://github.com/tara-sooo/math/actions/runs/47288841987), job 144892027219, 8816 jobs, FIRST_PARTY_AXIOM_AUDIT_OK: 2425 declarations, source policy passed.
- Shared API split 7e0e6af9a803f01ea19d3338a220271c720f9687: run [47289452590](https://github.com/tara-sooo/math/actions/runs/47289452590), job 144894044789, 8819 jobs, FIRST_PARTY_AXIOM_AUDIT_OK: 2429 declarations, source policy passed. `sharedCheckerSound` included.
- Eta.upper unconditional, original blob a4adfb791ec7ed064eda397ff7fc20219a0f50ef, depends only on propext, Classical.choice, Quot.sound. Alpha.smallExclusion and Alpha.jordanPieceTopology are verified.
- Epsilon.sample273_finiteClaim verified; full canonical 294-model evaluation is not verified. Stress run 47286138799/job 144883149631 failed while elaborating certificate arrays (deterministic 200000 heartbeats). Delta's 1750-model unreduced generatedModels and the separate canonical list must not be conflated. The shared model list is Delta.generatedModels.
- Alpha/Transport.lean and Epsilon/FullCheck.lean and their unimported data are preserved as candidates, not included in the successful full import closure. See individual reports docs/ALPHA.md etc. The count is the number of imported declarations, not a count of solved conjectures.
- The enhanced round-two contracts are separate from the above tested revisions. Their audit evidence is to be associated with the exact code commit, not inherited from these successes.

- Round-two enhanced contracts at 2930b840f53a1464c120fc6dc50dbe70bf565c2c: [47291626434](https://github.com/tara-sooo/math/actions/runs/47291626434), job 144901160666, 8825 jobs, FIRST_PARTY_AXIOM_AUDIT_OK: 2965 declarations. At 09139933a079fd08b1cdc05130aa1b0149cba967: [47292046322](https://github.com/tara-sooo/math/actions/runs/47292046322), job 144902528088, same 8825 jobs/2965 declarations, required policy passed. The optional Alpha.Transport probe failed on range_comp arguments and a dependent rewrite; the optional step's green conclusion is NOT a proof of that module. Subsequent integration fixes the two errors and promotes Transport to a required import; separate verification is necessary.
