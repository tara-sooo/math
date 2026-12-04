# 第2巡統合の検証記録

基盤第2版: 952f0374fccf760e4f55b4827eb86d8782cd85cc。各担当の固定headとCI（GitHub Actionsの実行結果・ログを照合）。担当枝を変更せず、モジュール選択統合。

|担当|固定head|CI|結果|
|---|---|---|---|
|α|dff5fd11fbf0eaf51951afcaaab17fdbecae6c28|[47371010006](https://github.com/tara-sooo/math/actions/runs/47371010006)|10 modules成功、Incidence失敗|
|β|d1dc640f42eb1e59e0a7a724f88158f14a2409da|[47372611559](https://github.com/tara-sooo/math/actions/runs/47372611559)|成功、8833 jobs, 3276 declarations|
|γ|e44a05b07715811ad12da2e8838ffc3a50994457|[47369633148](https://github.com/tara-sooo/math/actions/runs/47369633148)|成功、8827 jobs, 3194 declarations|
|δ|fd798ada88e500c5d32cbddeb1ad0a6a69d8ac41|[47369594664](https://github.com/tara-sooo/math/actions/runs/47369594664)|9 modules成功、Boundary失敗|
|ε|3e90326cfb7d16c49490e8de6f574481084d7e52|[47370407170](https://github.com/tara-sooo/math/actions/runs/47370407170)|core/profile/bench成功、full shards未完|
|ζ|19e26d021ccb4f9eb87a823b0e702e513e40b530|[47366496747](https://github.com/tara-sooo/math/actions/runs/47366496747)|成功、8828 jobs, 3292 declarations|
|η|cd5f3229c1d6a91c7303f926de53e96ec7743cb7|[47365999817](https://github.com/tara-sooo/math/actions/runs/47365999817)|成功、8830 jobs, 3041 declarations|

α prior full audit 47350025373 (2981 decls)。Incidence の outerRegion defeq・reflexive goal・sdiff_subset_compl 引数を統合側で修復試行。δの Boundary の membership notation、finiteCutpoints_finite の引数、outer coverage を修復し Matching を qualified exterior interval supply に接続。修復後は統合CIの必須対象にする。担当別の成功を統合全体の成功と見なさない。

ε: code head 1070904755254c56bfbac9d616ca7c617e396dbd, report-only head above. Core job 145171448686, profile job 145171449551, benchmark job 145173778813 success. Prior verified core job 145168951761 run 47369700491 (108.34s, RSS approx 8.56GB). 297 hints (50/117/130). Profile equality 1:03.08. FastBench two examples r2Bench938/r2Bench0, by decide +kernel, 91s compile, 1:34.53 wall, 14197636 kB max RSS. Full shards have failures; source preserved on the original role branch, excluded from root import until repaired. ModelUniverse.lean, Admissible and original generators unchanged. RoundTwoCheckBase, FastCheck, RoundTwoProfileData, FastBench and their dependencies integrated; no full 1750-model theorem claimed.

η: named audits for upper, jordan_dissection_volume, squareSideRigidity, smallScaleRigidity show only propext, Classical.choice, Quot.sound. All four integrated as mandatory audits.

Integration checkpoints:
- e180214677fff7ef3094ad3901ec124bccf40a8d / 47389821859: module integration, R4 providers & new assembly, exterior/Bundle fixes.
- b34e7cfa3d6ab497e4b565ba621be2741f78dcf7 / 47390176691: Alpha and Delta repairs.
- 5ebbe551a587160317933234378e2ccd1091feb8 / 47390505927: closure endpoint semantics, physical phase preservation.
At documentation write time these integrated builds were not yet confirmed complete. The exact run result is the authority, not the role-level checks above.
