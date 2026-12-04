# 曲線切断版Dudeney — 7担当共通基盤 第2版

証明参照: [圧縮第3巡](https://github.com/tara-sooo/math/tree/86e9ef98c57c541a31e3ab1f96f4de5295a3340d/research/dudeney-curved/proof-compression/round-03) と同じcommitの第2巡 §§1–2, 2.3, 3–8。監査済み [Statement](https://github.com/tara-sooo/math/blob/a9e560aeba72893dd021eaf1afd3978f69ba3ec5/research/dudeney-curved/statement-audit/Statement.lean) はコピー（blob 43f51a3a015e46725f7eb3f82d172f9cec7facf8）。上流 [Schoenflies](https://github.com/alonamaloh/schoenflies-lean/tree/05a43d29cde026618777db3d4e4316204ccca237) のLean v4.32.2、Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c および同manifestの全推移依存を固定。旧v4.19の多角形定理は不要。

この段階では証明義務をPropと明示引数に残す。基盤のビルド成功は問題の証明成功を意味しない。最終定理は引数なし MinimumFour（別途 ArbitraryScaleMinimumFour）。第2版では実incidence、再帰コア・順序付きreturn、実有限図式、共通生成器とタグ付き射影契約を追加する。弱いレコードの存在だけを本証明として用いない。

## Build
このディレクトリで elan が利用できる環境にて:
```sh
lake exe cache get
bash scripts/check.sh
```
manifestを削除したり lake update で暗黙に更新しない。CIは当該枝および担当枝のみ。Mathlib cacheは高速化であり、最終公開時には同じ固定ソースからの再構築も行う。ソース禁止語チェックと #print axioms の許可リスト検査は別々に実施。新たな公開定理、特に計算証明と最終定理を Audit.lean とスクリプトの必須リストに追加する。Audit.lean は Lean.collectAxioms でCurvedDudeneyのimport済み全宣言をモジュール索引で抽出して推移監査し、上流の代表定理を別途監査する。上流 Comparator の challenge は import しない。


## 第2巡
[担当仕様](docs/ROLES.md) が現在の作業契約。[初回統合のCI記録](docs/ROUND1-INTEGRATION.md) は初回成果の固定証拠。
RoundTwo.lean の assemble_v2 は条件付き定理であり、未構成の7証明引数が残る。Eta.upper, Alpha.smallExclusion は完成済み。ArbitraryScaleMinimumFour は別途面積剛性の証明を接続。元の監査済み Statement と依存固定を変更しない。
共通ファイルは統合担当所有。各担当の第1巡ブランチは保存し、第2巡は検証済み共通固定SHAから新規枝を作成。広いJordanクラスへの帰着は別研究から後で接続する。
