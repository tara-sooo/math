# 曲線切断版Dudeney — 共通基盤 v5（列挙不要）

主証明: [COMPRESSED-PROOF / AUDIT / LEAN-PLAN](https://github.com/tara-sooo/math/tree/6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f/research/dudeney-curved/enumeration-free-independent)。v4固定基盤 8509c389cb7720d36a5f81702d9fdb00ebf4b394。監査済み Statement.lean と Lean v4.32.2、Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c、Schoenflies 05a43d29cde026618777db3d4e4316204ccca237、全manifestを固定。

主組立は CurvedDudeney/RoundFive.lean の EnumerationFree.assemble_enumerationFree_with_rigidity。実有限同期化、角対応グラフ、有限帯の境界語、有限係数分離・完全性、6/7ペア構造排除を接続する。旧モデル検査は互換資産であり主経路の引数ではない。Providers の全フィールドは未完成の実提供証明の目標。

- [担当仕様](docs/ROLES.md)
- [依存関係](docs/ENUMERATION-FREE-DEPENDENCIES.md)
- [検証記録](docs/V5-VALIDATION.md)
- [v4担当仕様](docs/ROLES-v4.md)
- [v4検証記録](docs/ROUND3-INTEGRATION.md)

```sh
lake exe cache get
python3 scripts/check-v5-pins.py
lake build +CurvedDudeney.RoundFive
lake env lean AuditEnumerationFree.lean
bash scripts/check.sh
```
専用CIで旧資産・benchも再検証。全第一者推移公理監査とソースpolicyを保持する。新組立の型・証明依存監査を別途必須化。専用CI成功後、当該固定SHAから新規担当枝を作成する。既存担当枝や研究枝を変更しない。
