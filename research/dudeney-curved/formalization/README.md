# 曲線切断版Dudeney — 7担当共通基盤 第3版

主証明: [圧縮第4巡](https://github.com/tara-sooo/math/tree/c73239ab42e732c2f1ed65d1ac139a1707a45c19/research/dudeney-curved/proof-compression/round-04)、[LEAN-HANDOFF](https://github.com/tara-sooo/math/blob/c73239ab42e732c2f1ed65d1ac139a1707a45c19/research/dudeney-curved/proof-compression/round-04/LEAN-HANDOFF.md)。有限側は圧縮第3巡を維持。監査済み [Statement](https://github.com/tara-sooo/math/blob/a9e560aeba72893dd021eaf1afd3978f69ba3ec5/research/dudeney-curved/statement-audit/Statement.lean) は同一blob 43f51a3a015e46725f7eb3f82d172f9cec7facf8。Lean v4.32.2、Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c、Schoenflies 05a43d29cde026618777db3d4e4316204ccca237 と同manifestの全推移依存を固定。

第3版の主組立は RoundThree.lean。旧 RoundTwo.lean は互換資産。無限残余を排除して有限側に接続する。7つのproviderが残る（型宣言は証明ではない）。Eta.upper, Eta.jordan_dissection_volume, Eta.squareSideRigidity, Eta.smallScaleRigidity は第2巡で完成。面積剛性を新組立の外部引数にしない。
- [第3巡の担当仕様](docs/ROLES.md)
- [旧経路・新経路の比較](docs/R3-R4-DEPENDENCIES.md)
- [第2巡成果と統合CI記録](docs/ROUND2-INTEGRATION.md)
- [第1巡統合記録](docs/ROUND1-INTEGRATION.md)

## Build

このディレクトリで pinned elan 環境を使用。
```sh
lake exe cache get
bash scripts/check.sh
```
manifestを削除したりlake updateで更新しない。専用CIのrole結果、profile、bench、build/audit各stepを確認。source禁止語検査と全import済みCurvedDudeney宣言のLean.collectAxioms推移監査を必須とする。既存の未import候補は完成済み扱いしない。第2巡未成功εshardは原担当枝に保存。専用CI成功後、その固定SHAから第3巡の新規担当枝を作成する。第2巡担当枝・圧縮枝・一般化研究枝を変更しない。
